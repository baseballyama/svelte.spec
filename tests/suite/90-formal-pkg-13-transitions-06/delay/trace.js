import * as easing from 'svelte/easing';

/** Every line has the element and its directive, the clock time, and what happens. @param {string} key @param {any[]} rest */
const log = (key, ...rest) => console.log(JSON.stringify([key, performance.now(), ...rest]));

/**
 * A `css` function that returns the pieces; { t: k } is the number k * t, and { u: k } the number k * u.
 * @param {string} key @param {any[]} pieces
 */
const css = (key, pieces) => (/** @type {number} */ t, /** @type {number} */ u, /** @type {any[]} */ ...rest) => {
	log(key, 'css', t, u, ...rest);
	return pieces.map((p) => (typeof p === 'string' ? p : Number(('t' in p ? p.t * t : p.u * u).toFixed(6)))).join('');
};
/** @param {string} key */
const tick = (key) => (/** @type {number[]} */ ...args) => log(key, 'tick', ...args);

/** The configurations. @type {((key: string) => any)[]} */
const configs = [
	/* 0 */ (/** @type {string} */ key) => ({ duration: 100, css: css(key, ["width: ",{"t":100},"px"]), tick: tick(key) }),
	/* 1 */ (/** @type {string} */ key) => ({ delay: 30, duration: 100, css: css(key, ["width: ",{"t":100},"px","; ","opacity: ",{"u":1},""]), tick: tick(key) }),
	/* 2 */ (/** @type {string} */ key) => ({ delay: 50, css: css(key, ["height: ",{"t":40},"px"]), tick: tick(key) }),
	/* 3 */ (/** @type {string} */ key) => ({ delay: 30, duration: 50, css: css(key, ["margin-left: ",{"u":20},"px"]), tick: tick(key) }),
	/* 4 */ (/** @type {string} */ key) => ({ delay: 30, duration: 50, tick: tick(key) })
];

/**
 * A transition function that returns the configuration `i`, or a function that returns it.
 * @param {number} i @param {boolean} deferred
 */
const make = (i, deferred) => (/** @type {Element} */ node, /** @type {any} */ _, /** @type {{ direction: string }} */ { direction }) => {
	const key = `${node.id} ${direction}`;
	return deferred ? () => configs[i](key) : configs[i](key);
};

export const f0 = make(0, false);
export const f1 = make(1, false);
export const f2 = make(2, false);
export const f3 = make(3, false);
export const f4 = make(4, false);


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
	/* 0 */ (/** @type {string} */ key) => ({ duration: 100, css: css(key, ["  width :\t",{"t":100},"px ;\n opacity:",{"u":1},";\n"]) }),
	/* 1 */ (/** @type {string} */ key) => ({ duration: 100, css: css(key, ["margin-left: ",{"t":40},"px;background-color:red;;height: 3px"]) }),
	/* 2 */ (/** @type {string} */ key) => ({ duration: 100, css: css(key, ["color: blue; float: left; color :green;height:",{"u":7},"px"]) }),
	/* 3 */ (/** @type {string} */ key) => ({ duration: 100, css: css(key, ["--size: ",{"t":8},"px; border-top-width:",{"t":6},"px; ;opacity: 0"]) }),
	/* 4 */ (/** @type {string} */ key) => ({ duration: 100, css: css(key, [";width: 5px"]) }),
	/* 5 */ (/** @type {string} */ key) => ({ duration: 100, css: css(key, ["height: 5px; width; opacity: 0"]) }),
	/* 6 */ (/** @type {string} */ key) => ({ duration: 100, css: css(key, [" "]) }),
	/* 7 */ (/** @type {string} */ key) => ({ duration: 100, css: css(key, ["font-weight: bold;--Mixed-Case:1"]) })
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
export const f5 = make(5, false);
export const f6 = make(6, false);
export const f7 = make(7, false);


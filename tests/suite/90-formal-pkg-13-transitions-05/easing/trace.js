import * as easing from 'svelte/easing';

/** Every line has the element and its directive, the clock time, and what happens. @param {string} key @param {any[]} rest */
const log = (key, ...rest) => console.log(JSON.stringify([key, performance.now(), ...rest]));

/** @param {string} key */
const css = (key) => (/** @type {number[]} */ ...args) => {
	log(key, 'css', ...args);
	return `opacity: ${args[0]}`;
};
/** @param {string} key */
const tick = (key) => (/** @type {number[]} */ ...args) => log(key, 'tick', ...args);

/** The configurations. @type {((key: string) => any)[]} */
const configs = [
	/* 0 */ (/** @type {string} */ key) => ({ duration: 160, css: css(key), tick: tick(key) }),
	/* 1 */ (/** @type {string} */ key) => ({ duration: 160, easing: easing.linear, css: css(key), tick: tick(key) }),
	/* 2 */ (/** @type {string} */ key) => ({ duration: 160, easing: easing.cubicInOut, css: css(key), tick: tick(key) }),
	/* 3 */ (/** @type {string} */ key) => ({ duration: 160, easing: easing.quadOut, css: css(key), tick: tick(key) }),
	/* 4 */ (/** @type {string} */ key) => ({ duration: 160, easing: easing.backIn, css: css(key), tick: tick(key) }),
	/* 5 */ (/** @type {string} */ key) => ({ duration: 160, easing: easing.bounceOut, css: css(key), tick: tick(key) })
];

/**
 * A transition function that returns the configuration `i`, or a function that returns it.
 * @param {number} i @param {boolean} deferred
 */
const make = (i, deferred) => (/** @type {Element} */ node, /** @type {any} */ _, /** @type {{ direction: string }} */ { direction }) => {
	const key = `${node.id} ${direction}`;
	log(key, 'call');
	return deferred ? () => configs[i](key) : configs[i](key);
};

export const f0 = make(0, false);
export const f1 = make(1, false);
export const f2 = make(2, false);
export const f3 = make(3, false);
export const f4 = make(4, false);
export const f5 = make(5, false);


/** The events of an element with in: and out: directives. @param {Event} e */
export const event = (e) => log(`${/** @type {Element} */ (e.currentTarget).id} ${e.type.startsWith('intro') ? 'in' : 'out'}`, e.type);
/** The events of an element with a transition: directive. @param {Event} e */
export const event_both = (e) => log(`${/** @type {Element} */ (e.currentTarget).id} both`, e.type);

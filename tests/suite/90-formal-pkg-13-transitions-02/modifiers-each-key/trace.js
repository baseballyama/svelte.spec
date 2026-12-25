/** @param {Element} node @param {string} what */
const write = (node, what) => console.log(`${node.id}@${performance.now()}:${what}`);

/** @param {Event} e */
export const log = (e) => write(/** @type {Element} */ (e.currentTarget), e.type);

/** @param {Element} node @param {any} _ @param {{ direction: string }} options */
export function f(node, _, { direction }) {
	write(node, 'call ' + direction);
	return { duration: 100, easing: (/** @type {number} */ t) => t, css: (/** @type {number} */ t) => `opacity: ${t}` };
}

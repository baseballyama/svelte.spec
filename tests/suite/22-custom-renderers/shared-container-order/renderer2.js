import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2' });
/** one container shared by every crossing, represented in the DOM by <slot-node> elements */
export const shared = renderer.createFragment();
renderer.embed = (context) => {
	state.open += 1;
	const node = document.createElement('slot-node');
	return { node, container: shared, destroy: () => void (state.open -= 1) };
};
export { state };
export default renderer;

import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'a', host: false });
/** one container of renderer a shared by every crossing into the DOM; each crossing is a <span> */
export const scene_a = renderer.createFragment();
renderer.embed = () => {
	state.open += 1;
	const node = document.createElement('span');
	return { node, container: scene_a, destroy: () => void (state.open -= 1) };
};
export { state };
export default renderer;

import { createTestRenderer } from './renderer.js';
import renderer_a from './renderer-a.js';

const { renderer, state } = createTestRenderer({ name: 'b', host: false });
/** one container of renderer b shared by every crossing into renderer a; each crossing is an a <crossing> */
export const scene_b = renderer.createFragment();
renderer.embed = () => {
	state.open += 1;
	const node = renderer_a.createElement('crossing');
	return { node, container: scene_b, destroy: () => void (state.open -= 1) };
};
export { state };
export default renderer;

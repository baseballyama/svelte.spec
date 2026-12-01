import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2', embed: false });
/** one DOM container shared by every crossing of DOM content into this renderer */
export const guest = document.createElement('output');
renderer.host = () => {
	state.open += 1;
	const node = renderer.createElement('crossing');
	return { node, container: guest, destroy: () => void (state.open -= 1) };
};
export { state };
export default renderer;

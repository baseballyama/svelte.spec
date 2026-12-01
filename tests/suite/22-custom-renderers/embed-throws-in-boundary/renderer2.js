import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2', host: false });
renderer.embed = () => {
	throw new Error('nope');
};
export { state };
export default renderer;

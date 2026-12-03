import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2', embed: false });
export { state };
export default renderer;

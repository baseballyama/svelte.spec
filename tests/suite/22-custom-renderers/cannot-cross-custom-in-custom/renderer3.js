import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r3', embed: false });
export { state };
export default renderer;

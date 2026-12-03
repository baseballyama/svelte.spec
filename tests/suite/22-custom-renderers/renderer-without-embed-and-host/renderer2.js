import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'plain', embed: false, host: false });
export { state };
export default renderer;

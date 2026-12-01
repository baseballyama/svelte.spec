import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2' });
const error = new Error('rejected');
renderer.embed = () => { throw error; };
renderer.host = () => { throw error; };
export { state, error };
export default renderer;

import { createTestRenderer } from './renderer.js';

const { renderer } = createTestRenderer({ name: 'proxied' });
/** the property keys of the renderer object that were read */
export const used = new Set();
export default new Proxy(renderer, {
	get(target, key, receiver) {
		used.add(key);
		return Reflect.get(target, key, receiver);
	}
});

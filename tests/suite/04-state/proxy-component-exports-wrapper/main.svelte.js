import { mount, unmount } from 'svelte';
import Child from './Child.svelte';

export function run(target) {
	const instance = mount(Child, { target });
	const wrapper = new Proxy(instance, {});
	const s = $state(wrapper);
	const result = [s === wrapper, s.greet()];
	unmount(instance);
	return result;
}

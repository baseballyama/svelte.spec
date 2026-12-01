import { mount, unmount } from 'svelte';
import Child from './Child.svelte';

export function run(target) {
	const instance = mount(Child, { target });
	const s = $state(instance);
	const holder = $state({ instance: null });
	holder.instance = instance;
	const result = [s === instance, holder.instance === instance, s.greet()];
	unmount(instance);
	return result;
}

import { createClassComponent } from 'svelte/legacy';
import Child from './Child.svelte';

export function create(target) {
	return createClassComponent({ component: Child, target });
}

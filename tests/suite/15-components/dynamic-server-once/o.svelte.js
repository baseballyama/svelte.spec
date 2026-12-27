import A from './A.svelte';

export const o = {
	get C() {
		console.log('eval');
		return A;
	}
};

<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';

	let s0 = $state(1);
	let obj = $state({ a: 2 });
	const store = writable(3);
	let s3 = $state(4);
	let child;

	export const ops = {
		p0: () => { s0 = 10; },
		p2: () => { obj.a = 11; },
		p4: () => { $store = 12; },
		p6: () => { s3 = 13; },
		p8: () => { obj.a = undefined; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} bind:a={s0} bind:b={obj.a} bind:c={$store} bind:d={() => s3, (v) => (s3 = v)} />

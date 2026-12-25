<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';

	let s0 = $state(1);
	let obj = $state({ a: 2 });
	const store = writable(3);
	let s3 = $state(4);
	let s4 = $state(0);
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 5, value: v0 }); });
	$effect(() => { const v0 = obj.a; console.log({ effect: 6, value: v0 }); });
	$effect(() => { const v0 = $store; console.log({ effect: 7, value: v0 }); });
	$effect(() => { const v0 = s3; console.log({ effect: 8, value: v0 }); });
	$effect(() => { const v0 = s4; console.log({ effect: 9, value: v0 }); });

	export const ops = {
		p2: () => s0,
		p5: () => obj.a,
		p8: () => $store,
		p11: () => s3,
		p16: () => { s0 = 1; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} bind:a={s0} bind:b={obj.a} bind:c={$store} bind:d={() => s3, (v0) => { const v1 = (s3 = v0 * 2); const v2 = s4; s4 = v2 + 1; }} bind:e={() => s3, () => {}} />

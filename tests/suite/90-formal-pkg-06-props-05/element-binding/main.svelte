<script>
	import Child from './Child.svelte';

	let s0 = $state('zero');
	let s1 = $state('one');
	let child;
	$effect(() => { const v0 = s0; console.log({ effect: 2, value: v0 }); });
	$effect(() => { const v0 = s1; console.log({ effect: 3, value: v0 }); });

	export const ops = {
		p1: () => s0,
		p3: () => s1,
		p4: () => { s0 = 'new'; },
		p6: () => { s1 = 'one'; },
		p8: () => { s1 = 'newer'; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} bind:b={s1} />

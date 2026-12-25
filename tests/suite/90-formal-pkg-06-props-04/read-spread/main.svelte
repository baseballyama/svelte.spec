<script>
	import Child from './Child.svelte';

	let obj = $state({});
	let child;

	export const ops = {
		p0: () => { obj.a = 1; },
		p2: () => { obj.b = 2; },
		p3: () => { obj.b = 3; },
		p4: () => { delete obj.b; },
		p6: () => { delete obj.a; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a="attribute" {...obj} />

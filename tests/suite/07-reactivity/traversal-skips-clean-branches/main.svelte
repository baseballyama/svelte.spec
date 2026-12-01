<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let n = $state(0);
	let x = $state(0);
	let show = $state(true);
	$effect(() => {
		console.log('main effect ' + n);
	});
</script>

<A {n} set={(v) => (x = v)} />
<B {x} label="direct" />
{#if show}<B {x} label="in branch" />{/if}
<button onclick={() => n++}>x</button>

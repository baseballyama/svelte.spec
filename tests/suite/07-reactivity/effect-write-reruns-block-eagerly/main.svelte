<script>
	import Child from './Child.svelte';
	import Setter from './Setter.svelte';
	import Writer from './Writer.svelte';
	let s = $state({ show: true, w: 0 });
	let n = $state(0);
	$effect(() => {
		console.log('C ' + n + ' span=' + (document.querySelector('span')?.textContent ?? 'none'));
	});
</script>

<button onclick={() => n++}>x</button>
<Writer {n} {s} />
<Setter {n} {s} />
{#if s.show}<Child {n} {s} />{/if}

<script>
	import Child from './Child.svelte';
	let n = $state(0);
	let m = $state(0);
	$effect.pre(() => {
		console.log('parent pre m=' + m);
	});
	$effect(() => {
		console.log('parent effect m=' + m + ' n=' + n);
	});
	function render(v) {
		console.log('render m ' + v);
		return v;
	}
</script>

<p>{render(m)}</p>
<Child {n} setter={(v) => (m = v)} />
<button onclick={() => n++}>x</button>

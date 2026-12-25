<script>
	let state = $state('a');
	let other = $state('x');
	let derived = $derived.by(() => state + 'b');
	let another = $derived('x');
	let props = $props();
</script>

<p>{other}</p>
<p>{another}</p>
<p>{state} {derived} {typeof props}</p>

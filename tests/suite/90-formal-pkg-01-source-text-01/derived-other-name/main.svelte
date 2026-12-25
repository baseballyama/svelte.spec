<script>
	let x = 0, y;
	import { derived as state } from 'svelte/store';
	const f = () => $state;
	$: y = x;
</script>

<p>text</p>

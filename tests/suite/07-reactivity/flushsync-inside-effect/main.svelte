<script>
	import { flushSync } from 'svelte';
	let count = $state(0);
	let other = $state(0);
	$effect(() => {
		console.log('other ' + other);
	});
	$effect(() => {
		if (count > 0) {
			other = count;
			flushSync();
			console.log('after nested flush ' + document.querySelector('p').textContent);
		}
	});
</script>

<button onclick={() => count++}>go</button>
<p>{other}</p>

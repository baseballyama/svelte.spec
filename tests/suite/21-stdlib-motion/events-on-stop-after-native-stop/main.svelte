<script>
	import { on } from 'svelte/events';

	let { stopNative = true } = $props();

	function outer(node) {
		if (stopNative) {
			node.addEventListener('click', (e) => {
				e.stopPropagation();
				console.log('native');
			});
		}
		return on(node, 'click', () => console.log('on div'));
	}
</script>

<main {@attach () => on(document.body, 'click', () => console.log('on body'))}>
	<div {@attach outer}>
		<button onclick={(e) => { e.stopPropagation(); console.log('button'); }}>b</button>
	</div>
</main>

<script>
	import { handlers } from 'svelte/legacy';
	function first(e) {
		console.log('first', this.tagName, e.type);
	}
	function second(e) {
		console.log('second', this.tagName);
	}
</script>

<button onclick={handlers(null, first, undefined, second)}>x</button>

<script>
	import { handlers } from 'svelte/legacy';
	function a(e) {
		console.log('a', e.type, this.tagName);
	}
	function b(e) {
		console.log('b');
		e.stopImmediatePropagation();
	}
	function c() {
		console.log('c');
	}
</script>

<button onclick={handlers(a, b, c)}>x</button>

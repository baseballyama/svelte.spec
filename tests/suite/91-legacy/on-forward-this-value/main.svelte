<script>
	import Widget from './Widget.svelte';
	function foo() {
		console.log('foo', this.tagName);
	}
	function bar() {
		console.log('bar', this.exists);
	}
</script>

<Widget on:click={foo} on:bar={bar} />

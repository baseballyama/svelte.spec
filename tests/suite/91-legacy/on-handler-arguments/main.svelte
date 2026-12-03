<script>
	import Child from './Child.svelte';
	function log(kind) {
		return function () {
			console.log(kind, arguments.length, arguments[0]?.type);
		};
	}
	const inline = log('element');
</script>

<button class="el" on:click={inline}>element</button>
<button class="inl" on:click={function () { console.log('inline', arguments.length, arguments[0].type); }}>inline</button>
<Child on:click={log('forwarded')} on:custom={log('dispatcher')} />

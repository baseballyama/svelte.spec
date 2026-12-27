<script>
	let x = 1;
	function f() { x = 2; }
</script>

<img src="a.png">
<div onclick={f}>{x}</div>
<p is="a-b" />
{#if x} {/if}
<style>.unused { color: red }</style>

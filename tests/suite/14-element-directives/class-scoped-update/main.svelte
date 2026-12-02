<script>
	let foo = $state(false);
	let bar = $state(true);
</script>

<button onclick={() => (foo = !foo)}>foo</button>
<button onclick={() => (bar = !bar)}>bar</button>
<div id="ref"></div>
<div class="foo" class:bar class:foo></div>
<span class="football" class:bar class:foo></span>
<div><span class="foo" class:bar class:foo class:not-foo={!foo}></span></div>

<style>
	div {
		color: red;
	}
	div > span {
		font-weight: bold;
	}
</style>

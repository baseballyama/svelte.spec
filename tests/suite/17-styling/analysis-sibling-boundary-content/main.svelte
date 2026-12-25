<div><p class="a">a</p><svelte:boundary><span class="b">b</span></svelte:boundary></div>
<div><svelte:boundary><p class="c">c</p></svelte:boundary><span class="d">d</span></div>

<style>
	p + .b { color: red; }
	p ~ .d { color: red; }
</style>

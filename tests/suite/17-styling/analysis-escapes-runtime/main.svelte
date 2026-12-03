<script>
	let on = $state(false);
</script>

<button onclick={() => (on = true)}>on</button>
<p class="a:b">a</p>
<p class="c">c</p>
<p id="123">id</p>
<p class:foo:bar={on}>dir</p>
<p class="a🙂b">emoji</p>

<style>
	.a\:b { color: red; }
	.\63 { color: red; }
	#\31 23 { color: red; }
	.foo\:bar { color: red; }
	.a\1f642 b { color: red; }
</style>

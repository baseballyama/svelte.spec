<script>
	let { unknown } = $props();
</script>

<p class={unknown}>dynamic</p>
<p class="foo">static</p>
<p class="bar">other</p>
<div id="foo">id</div>
<div id="bar">other id</div>
<i class="probe"></i>

<style>
	.foo { color: red; }
	#foo { color: red; }
	.probe { outline-style: dotted; }
</style>

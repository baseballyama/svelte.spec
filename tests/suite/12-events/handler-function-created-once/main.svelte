<script>
	let count = $state(0);
</script>

<button onclick={function f() { f.n = (f.n ?? 0) + 1; count++; console.log('click', f.n); }}>{count}</button>
<p onping={function g() { g.n = (g.n ?? 0) + 1; console.log('ping', g.n); }}></p>

<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h1 aria-hidden="false">x</h1>
<h1 aria-hidden>x</h1>
<h1 aria-activedescendant="a">x</h1>
<h1 aria-activedescendant="a" tabindex="-1">x</h1>
<h1 aria-activedescendant="a" {...x}>x</h1>
<h1 aria-labeledby="a">x</h1>

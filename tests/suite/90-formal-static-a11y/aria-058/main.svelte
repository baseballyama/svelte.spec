<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h6 aria-hidden="false">x</h6>
<h6 aria-hidden>x</h6>
<h6 aria-activedescendant="a">x</h6>
<h6 aria-activedescendant="a" tabindex="-1">x</h6>
<h6 aria-activedescendant="a" {...x}>x</h6>
<h6 aria-labeledby="a">x</h6>

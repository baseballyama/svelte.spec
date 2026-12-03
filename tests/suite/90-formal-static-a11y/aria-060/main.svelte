<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<button aria-hidden="false">x</button>
<button aria-hidden>x</button>
<button aria-activedescendant="a">x</button>
<button aria-activedescendant="a" tabindex="-1">x</button>
<button aria-activedescendant="a" {...x}>x</button>
<button aria-labeledby="a">x</button>

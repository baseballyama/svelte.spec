<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<img alt='photo'>
<img alt=photo>
<img alt="photo" aria-hidden={x}>
<img alt="photo" aria-hidden="">
<img alt="photo" ARIA-HIDDEN="true">
<img alt="photo" {@attach f}>
<img alt="photo" role="none">
<img alt="photo" hidden>
<img alt="photo" src="photo">

<script>
	function f() {
		return {};
	}
	let items = $state([1, 2]);
</script>

<div transition:f></div>
<div in:f={{ duration: 1 }}></div>
<div out:f|global></div>
<div transition:f|local={{}}></div>
<div in:f="{{ x: 1 }}"></div>
<div out:f = {{}}></div>
<div transition:f|global|local></div>
<div in:f|foo></div>

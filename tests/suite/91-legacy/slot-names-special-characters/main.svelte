<script>
	import Nested from './Nested.svelte';
</script>

<Nested>
	<h1 slot="header1">1</h1>
	<h2 slot="-header2_">2</h2>
	<h3 slot="3header">3</h3>
	<h4 slot="_header4">4</h4>
	<h5 slot="header&amp;5">5</h5>
	<h6 slot="a b">6</h6>
</Nested>

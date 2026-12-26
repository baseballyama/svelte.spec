<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<button on>a</button>
<button on="x">a</button>
<button ONCLICK="x">a</button>
<button Onclick>a</button>
<button oNclick="a{e}">a</button>
<button data-onclick="x">a</button>
<Child onclick="x" onfoo onbar="a{e}" on="" />
<svelte:element this={'b'} OnClick="x">a</svelte:element>

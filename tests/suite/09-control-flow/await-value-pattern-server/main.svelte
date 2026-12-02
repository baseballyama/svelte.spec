<script>
	const value = { a: 1, 'b-c': 2, nested: [[4, 5], { d: 6 }] };
</script>

<p>{#await value then { 'b-c': quoted, nested: [[x, ...xs], { d, e = d * 2 }] }}{quoted}:{x}:{xs.join()}:{d}:{e}{/await}</p>
<p>{#await {} then { a = 'dflt' }}{a}{/await}</p>

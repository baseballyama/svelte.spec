<script>
	import './define.js';

	const a = { value: 'test', other: 'o' };
	const b = { obj: { a: 1 }, n: null, s: 'x', f: () => 1 };
</script>

<ce-t-spread-def {...a}></ce-t-spread-def>
<ce-t-spread-undef {...b}></ce-t-spread-undef>

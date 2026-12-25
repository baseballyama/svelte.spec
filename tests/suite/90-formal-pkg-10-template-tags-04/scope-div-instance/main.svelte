<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

<i>{show(typeof b === 'undefined' ? undefined : b)}</i><div>{let b = 'inner'}<i>{show(typeof b === 'undefined' ? undefined : b)}</i><p>{show(typeof b === 'undefined' ? undefined : b)}{#if true}{show(typeof b === 'undefined' ? undefined : b)}{/if}</p></div><div>{show(typeof b === 'undefined' ? undefined : b)}</div>

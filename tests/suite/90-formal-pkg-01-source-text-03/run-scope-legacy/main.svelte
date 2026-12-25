<script module>
	const m = 'module script';
	const s = 'module script, shadowed';
	const fromModule = () => [(typeof m === 'undefined' ? 'nothing' : m), (typeof i === 'undefined' ? 'nothing' : i), (typeof s === 'undefined' ? 'nothing' : s), (typeof c === 'undefined' ? 'nothing' : c), (typeof imported === 'undefined' ? 'nothing' : imported)];
	{
		const c = 'block';
	}
</script>

<script>
	import imported from './other.js';
	const i = 'instance script';
	const s = 'instance script, shadowing';
	const fromInstance = () => [(typeof m === 'undefined' ? 'nothing' : m), (typeof i === 'undefined' ? 'nothing' : i), (typeof s === 'undefined' ? 'nothing' : s), (typeof c === 'undefined' ? 'nothing' : c), (typeof imported === 'undefined' ? 'nothing' : imported)];
</script>

<p>{fromModule().join('; ')}</p>
<p>{fromInstance().join('; ')}</p>
<p>{[(typeof m === 'undefined' ? 'nothing' : m), (typeof i === 'undefined' ? 'nothing' : i), (typeof s === 'undefined' ? 'nothing' : s), (typeof c === 'undefined' ? 'nothing' : c), (typeof imported === 'undefined' ? 'nothing' : imported)].join('; ')}</p>

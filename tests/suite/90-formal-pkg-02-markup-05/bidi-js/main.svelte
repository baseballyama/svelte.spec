<script module>
	export const m = ['', 'a‪b‪', '', '\u2066'];
</script>

<script>
	let a = { '': 0, '⁩': 1 };
	let b = [``, `‪${''}x${''}\u202e`, /‪/, '\\u202a', String.raw`\\u202a`];
	// ‪
	let c = '';
</script>

<p title={'x' + '‪'} class="{''}">{a}{b}{c}{m}{''}{'‪'}</p>

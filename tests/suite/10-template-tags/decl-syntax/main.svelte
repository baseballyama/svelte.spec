<script>
	let letter = $state('a');
	let type = $state(0);
</script>

{let a = 1, b = a + 1;}
{const { c, d: [e] } = { c: 1, d: [2] }}
{let f}
{ let g = 1 }
{letter}{type = 1}
{a}{b}{c}{e}{f}{g}

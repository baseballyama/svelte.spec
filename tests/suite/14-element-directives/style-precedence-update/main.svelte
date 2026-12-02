<script>
	let foo = $state('font-size: 20px; color: blue;');
	let baz = 'red';
	let bar = '32';
	let bg = $state('gre');
	let borderColor = $state('green');
</script>

<button onclick={() => (foo = 'font-size: 50px; color: green; margin-top: 1px;')}>attribute</button>
<p
	style:font-size="{bar}px"
	style:color={baz}
	style="{foo}"
	style:background-color="{bg}en"
	style:border-top-color={borderColor}
></p>

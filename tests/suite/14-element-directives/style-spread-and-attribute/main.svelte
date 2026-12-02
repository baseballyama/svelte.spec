<script>
	let spread = $state({ style: 'color: red;' });
	let color = $state('green');
	let style = $state('color: blue;');
</script>

<button onclick={() => (color = null)}>no color</button>
<button onclick={() => (spread = { style: 'color: yellow; padding-top: 30px;' })}>spread</button>
<button onclick={() => { spread = {}; style = 'color: blue; background-color: green;'; }}>attribute</button>
<button onclick={() => (color = 'purple')}>purple</button>
<p style:color {style} {...spread}></p>
<p style:color={null} {...{ style: 'color: red' }} style="color: blue"></p>

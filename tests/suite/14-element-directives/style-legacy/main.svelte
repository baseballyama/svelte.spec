<svelte:options runes={false} />

<script>
	let myColor = 'red';
	let width = '65px';
	let absolute = false;
	let bold = true;
	let bg = 'red';
	let translate_x = '45px';
	let border_width = 100;
	let border_color;
	function change() {
		myColor = 'pink';
		width = '100vh';
		absolute = true;
		bold = false;
		bg = undefined;
		translate_x = '100%';
		border_width = 20;
		border_color = 'yellow';
	}
</script>

<button on:click={change}>change</button>
<p style:color={myColor} style:width style:position={absolute ? 'absolute' : null} style:font-weight={bold ? 700 : 100}></p>
<p style:--border-color={myColor} style:background-color={bg}></p>
<p style:color={'green'} style:transform="translateX({translate_x})" style:--border="{border_width}px 0 {border_color || 'pink'}"></p>
{#each [1] as _}
	<p style:color={myColor}></p>
{/each}

<svelte:options customRenderer="./renderer.js" />
<script>
	const t = true;
	const obj = { a: 1 };
</script>
<box muted={t} hidden={false} xlink:href="x" readonly={t} innerHTML="h" textContent={1} srcObject={obj}></box>
<my-el prop={obj} class="c"></my-el>
<video muted={t} autoplay={t}></video>

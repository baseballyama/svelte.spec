<script>
	let { x, tag, C, f } = $props();
</script>

<svelte:element this={'img'} src="a"></svelte:element>
<svelte:element this={'a'} href="#"></svelte:element>
<svelte:element this={'a'}></svelte:element>
<svelte:element this={'button'}></svelte:element>
<svelte:element this={'h1'}></svelte:element>
<svelte:element this={'label'}></svelte:element>
<svelte:element this={'iframe'}></svelte:element>
<svelte:element this={'area'}></svelte:element>
<svelte:element this={'object'}></svelte:element>
<svelte:element this={'html'}></svelte:element>
<svelte:element this={'marquee'}></svelte:element>
<svelte:element this={'blink'}></svelte:element>
<svelte:element this={'video'} src="v"></svelte:element>
<svelte:element this={'li'} role="listitem"></svelte:element>
<svelte:element this={'img'} role="button" alt="a"></svelte:element>
<svelte:element this={'input'} type="image"></svelte:element>
<svelte:element this={'input'} autocomplete="bogus"></svelte:element>
<svelte:element this={'figcaption'}></svelte:element>
<svelte:element this={'meta'} aria-hidden="true"></svelte:element>
<svelte:element this={'h2'} aria-hidden="true"></svelte:element>
<svelte:element this={'p'} role="button"></svelte:element>
<svelte:element this={'ul'} role="tab"></svelte:element>
<svelte:element this={'input'} aria-level="1"></svelte:element>
<svelte:element this="img" src="a"></svelte:element>
<svelte:element this={x ? 'img' : 'a'} href="#"></svelte:element>
<svelte:element this={"figure"}>x<figcaption>c</figcaption>x</svelte:element>
<svelte:element this={"label"}>x</svelte:element>

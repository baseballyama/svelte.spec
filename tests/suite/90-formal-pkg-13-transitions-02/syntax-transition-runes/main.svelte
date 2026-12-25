<script>
	const p = {};
	function f() {
		return {};
	}
	const t = { f, 'my-fn': { g: f } };
	const tag = 'li';
	const xs = [1];
</script>

<p transition:f></p>
<div><p transition:f>text <b transition:f>{tag}</b></p></div>
<svelte:element this={tag} transition:f>{#if tag}<i transition:f></i>{/if}</svelte:element>
<p transition:f={p}></p>
<div><p transition:f={p}>text <b transition:f={p}>{tag}</b></p></div>
<svelte:element this={tag} transition:f={p}>{#if tag}<i transition:f={p}></i>{/if}</svelte:element>
<p transition:f={{ x: 1 }}></p>
<div><p transition:f={{ x: 1 }}>text <b transition:f={{ x: 1 }}>{tag}</b></p></div>
<svelte:element this={tag} transition:f={{ x: 1 }}>{#if tag}<i transition:f={{ x: 1 }}></i>{/if}</svelte:element>
<p transition:f="{p}"></p>
<div><p transition:f="{p}">text <b transition:f="{p}">{tag}</b></p></div>
<svelte:element this={tag} transition:f="{p}">{#if tag}<i transition:f="{p}"></i>{/if}</svelte:element>
<p transition:f='{p}'></p>
<div><p transition:f='{p}'>text <b transition:f='{p}'>{tag}</b></p></div>
<svelte:element this={tag} transition:f='{p}'>{#if tag}<i transition:f='{p}'></i>{/if}</svelte:element>
<p transition:f = {p}></p>
<div><p transition:f = {p}>text <b transition:f = {p}>{tag}</b></p></div>
<svelte:element this={tag} transition:f = {p}>{#if tag}<i transition:f = {p}></i>{/if}</svelte:element>
<p transition:f
	=
	"{p}"></p>
<div><p transition:f
	=
	"{p}">text <b transition:f
	=
	"{p}">{tag}</b></p></div>
<svelte:element this={tag} transition:f
	=
	"{p}">{#if tag}<i transition:f
	=
	"{p}"></i>{/if}</svelte:element>
<p transition:f={/* c */ p}></p>
<div><p transition:f={/* c */ p}>text <b transition:f={/* c */ p}>{tag}</b></p></div>
<svelte:element this={tag} transition:f={/* c */ p}>{#if tag}<i transition:f={/* c */ p}></i>{/if}</svelte:element>
<p transition:f="{f({ y: `}` })}"></p>
<div><p transition:f="{f({ y: `}` })}">text <b transition:f="{f({ y: `}` })}">{tag}</b></p></div>
<svelte:element this={tag} transition:f="{f({ y: `}` })}">{#if tag}<i transition:f="{f({ y: `}` })}"></i>{/if}</svelte:element>
<p transition:t.f={p}></p>
<div><p transition:t.f={p}>text <b transition:t.f={p}>{tag}</b></p></div>
<svelte:element this={tag} transition:t.f={p}>{#if tag}<i transition:t.f={p}></i>{/if}</svelte:element>
<p transition:t?.f={p}></p>
<div><p transition:t?.f={p}>text <b transition:t?.f={p}>{tag}</b></p></div>
<svelte:element this={tag} transition:t?.f={p}>{#if tag}<i transition:t?.f={p}></i>{/if}</svelte:element>
<p transition:t.my-fn.g={p}></p>
<div><p transition:t.my-fn.g={p}>text <b transition:t.my-fn.g={p}>{tag}</b></p></div>
<svelte:element this={tag} transition:t.my-fn.g={p}>{#if tag}<i transition:t.my-fn.g={p}></i>{/if}</svelte:element>
<p transition:f|local={p}></p>
<div><p transition:f|local={p}>text <b transition:f|local={p}>{tag}</b></p></div>
<svelte:element this={tag} transition:f|local={p}>{#if tag}<i transition:f|local={p}></i>{/if}</svelte:element>
<p transition:f|global={p}></p>
<div><p transition:f|global={p}>text <b transition:f|global={p}>{tag}</b></p></div>
<svelte:element this={tag} transition:f|global={p}>{#if tag}<i transition:f|global={p}></i>{/if}</svelte:element>
<p transition:f|local|global={p}></p>
<div><p transition:f|local|global={p}>text <b transition:f|local|global={p}>{tag}</b></p></div>
<svelte:element this={tag} transition:f|local|global={p}>{#if tag}<i transition:f|local|global={p}></i>{/if}</svelte:element>
<p transition:f|foo={p}></p>
<div><p transition:f|foo={p}>text <b transition:f|foo={p}>{tag}</b></p></div>
<svelte:element this={tag} transition:f|foo={p}>{#if tag}<i transition:f|foo={p}></i>{/if}</svelte:element>
<p transition:f|global|foo|global={p}></p>
<div><p transition:f|global|foo|global={p}>text <b transition:f|global|foo|global={p}>{tag}</b></p></div>
<svelte:element this={tag} transition:f|global|foo|global={p}>{#if tag}<i transition:f|global|foo|global={p}></i>{/if}</svelte:element>

<script>let x = $state(true); let html = '<meta name="x">';</script>
<svelte:head>{#if x}<link rel="icon" href="a.png" />{/if}{@html html}<style>p { color: red; }</style></svelte:head>

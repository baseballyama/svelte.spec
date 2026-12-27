<svelte:options runes />
<script>
</script>

<div style:color={"red"} style:top|important={"1px"} style:--x={"a \"b\" & <c>"} style:--X={0} style:width={""}></div><div style:--a|important={1} style:--b={2}></div><div style:color={null} style:top={undefined} style:left={""}></div><svelte:element this={"div"} style:color={"red"} style:top={null}></svelte:element><svelte:element this={"div"} style:top={null}></svelte:element>

<svelte:options runes />
<script>
</script>

<div {...{ "style": "color: red; top: 1px" }} style:top={"2px"}></div><div style={"left: 0px"} {...{ "style": "color: red" }} style:color={null}></div><div {...{ "style": "left: 0px" }} style={"color: \"&<\"; --y: \"&<\""} style:color={"red"}></div>

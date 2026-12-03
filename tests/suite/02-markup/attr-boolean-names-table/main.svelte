<script>
	let { on = true, off = false } = $props();
</script>

<div data-name="allowfullscreen"><section allowfullscreen={on}></section><section allowfullscreen={off}></section></div>
<div data-name="async"><script async={on}></script><script async={off}></script></div>
<div data-name="autofocus"><input autofocus={on} /><input autofocus={off} /></div>
<div data-name="autoplay"><video autoplay={on}></video><video autoplay={off}></video></div>
<div data-name="checked"><input checked={on} /><input checked={off} /></div>
<div data-name="controls"><video controls={on}></video><video controls={off}></video></div>
<video data-name="default"><track default={on} /><track default={off} /></video>
<div data-name="defer"><script defer={on}></script><script defer={off}></script></div>
<div data-name="disabled"><button disabled={on}></button><button disabled={off}></button></div>
<div data-name="disablepictureinpicture"><video disablepictureinpicture={on}></video><video disablepictureinpicture={off}></video></div>
<div data-name="disableremoteplayback"><video disableremoteplayback={on}></video><video disableremoteplayback={off}></video></div>
<div data-name="formnovalidate"><button formnovalidate={on}></button><button formnovalidate={off}></button></div>
<div data-name="indeterminate"><input indeterminate={on} /><input indeterminate={off} /></div>
<div data-name="inert"><div inert={on}></div><div inert={off}></div></div>
<div data-name="ismap"><img ismap={on} /><img ismap={off} /></div>
<div data-name="loop"><audio loop={on}></audio><audio loop={off}></audio></div>
<div data-name="multiple"><select multiple={on}></select><select multiple={off}></select></div>
<div data-name="muted"><video muted={on}></video><video muted={off}></video></div>
<div data-name="nomodule"><script nomodule={on}></script><script nomodule={off}></script></div>
<div data-name="novalidate"><form novalidate={on}></form><form novalidate={off}></form></div>
<div data-name="open"><details open={on}></details><details open={off}></details></div>
<div data-name="playsinline"><video playsinline={on}></video><video playsinline={off}></video></div>
<div data-name="readonly"><input readonly={on} /><input readonly={off} /></div>
<div data-name="required"><input required={on} /><input required={off} /></div>
<div data-name="reversed"><ol reversed={on}></ol><ol reversed={off}></ol></div>
<div data-name="seamless"><section seamless={on}></section><section seamless={off}></section></div>
<select data-name="selected"><option>x</option><option selected={on}>a</option><option selected={off}>b</option></select>
<div data-name="webkitdirectory"><input webkitdirectory={on} /><input webkitdirectory={off} /></div>

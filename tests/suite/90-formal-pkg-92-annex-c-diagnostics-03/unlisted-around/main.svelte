<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<label><constructor {...rest}></constructor></label>
<figure><constructor {...rest}>{#if x}<figcaption>x</figcaption>{/if}</constructor></figure>
<section><constructor {...rest}>{#if x}<header role="banner">x</header>{/if}</constructor></section>
<dialog><constructor {...rest}>{#if x}<input autofocus>{/if}</constructor></dialog>
<label><toString {...rest}></toString></label>
<figure><toString {...rest}>{#if x}<figcaption>x</figcaption>{/if}</toString></figure>
<section><toString {...rest}>{#if x}<header role="banner">x</header>{/if}</toString></section>
<dialog><toString {...rest}>{#if x}<input autofocus>{/if}</toString></dialog>
<label><valueOf {...rest}></valueOf></label>
<figure><valueOf {...rest}>{#if x}<figcaption>x</figcaption>{/if}</valueOf></figure>
<section><valueOf {...rest}>{#if x}<header role="banner">x</header>{/if}</valueOf></section>
<dialog><valueOf {...rest}>{#if x}<input autofocus>{/if}</valueOf></dialog>
<label><hasOwnProperty {...rest}></hasOwnProperty></label>
<figure><hasOwnProperty {...rest}>{#if x}<figcaption>x</figcaption>{/if}</hasOwnProperty></figure>
<section><hasOwnProperty {...rest}>{#if x}<header role="banner">x</header>{/if}</hasOwnProperty></section>
<dialog><hasOwnProperty {...rest}>{#if x}<input autofocus>{/if}</hasOwnProperty></dialog>
<label><isPrototypeOf {...rest}></isPrototypeOf></label>
<figure><isPrototypeOf {...rest}>{#if x}<figcaption>x</figcaption>{/if}</isPrototypeOf></figure>
<section><isPrototypeOf {...rest}>{#if x}<header role="banner">x</header>{/if}</isPrototypeOf></section>
<dialog><isPrototypeOf {...rest}>{#if x}<input autofocus>{/if}</isPrototypeOf></dialog>
<label><propertyIsEnumerable {...rest}></propertyIsEnumerable></label>
<figure><propertyIsEnumerable {...rest}>{#if x}<figcaption>x</figcaption>{/if}</propertyIsEnumerable></figure>
<section><propertyIsEnumerable {...rest}>{#if x}<header role="banner">x</header>{/if}</propertyIsEnumerable></section>
<dialog><propertyIsEnumerable {...rest}>{#if x}<input autofocus>{/if}</propertyIsEnumerable></dialog>
<label><toLocaleString {...rest}></toLocaleString></label>
<figure><toLocaleString {...rest}>{#if x}<figcaption>x</figcaption>{/if}</toLocaleString></figure>
<section><toLocaleString {...rest}>{#if x}<header role="banner">x</header>{/if}</toLocaleString></section>
<dialog><toLocaleString {...rest}>{#if x}<input autofocus>{/if}</toLocaleString></dialog>

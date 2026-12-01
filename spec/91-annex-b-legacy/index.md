---
id: sec-annex-b-legacy
title: Annex B (normative) Legacy mode
---

This annex specifies the features of Svelte 5 that exist for compatibility with Svelte 4 components. They are normative: a conforming implementation that claims the `legacy` profile ([[ref:sec-conformance]]) MUST implement them as specified here. Most of them apply only to components compiled in **legacy mode** ([[ref:sec-term-legacy-mode]], [[ref:sec-determinecomponentmode]]); a few (`on:` directives on components, `let:` directives, slot elements, `svelte:component`, `svelte:self`, `svelte:fragment`, the `svelte/legacy` module and the `compatibility.componentApi` option) are also accepted in runes mode, where the clause that specifies them says so.

The body of this document specifies runes mode and every feature that behaves the same in both modes. In legacy mode, the following differ, and are specified in this annex:

| Feature | Clause |
|---|---|
| top-level `let` declarations of the instance script as reactive state, invalidated by assignment | [[ref:sec-legacy-state]] |
| reactive statements (`$:`) | [[ref:sec-legacy-reactive-declarations]] |
| props declared with `export let`, `$$props`, `$$restProps`, the `accessors` and `immutable` options | [[ref:sec-legacy-props]] |
| the `on:` directive, component events and `createEventDispatcher` | [[ref:sec-on-directive]] |
| slot elements, the `slot` attribute, `svelte:fragment`, the `let:` directive and `$$slots` | [[ref:sec-legacy-slots]] |
| `svelte:component` and `svelte:self` | [[ref:sec-legacy-dynamic-components]] |
| `beforeUpdate` and `afterUpdate` | [[ref:sec-legacy-lifecycle]] |
| the Svelte 4 component API (`compatibility.componentApi: 4`) and the `svelte/legacy` module | [[ref:sec-legacy-component-api]] |

## Terminology {#sec-legacy-terminology}

A **legacy component** is a component compiled in legacy mode. A legacy component is either **marked** or **unmarked** ([[ref:sec-unmarked-legacy]]): it is unmarked when it uses no syntax that only legacy mode gives a meaning to and was not forced into legacy mode by the `runes` option. The two kinds differ only in how template expressions track their dependencies ([[ref:sec-legacy-template-expressions]]).

The **instance bindings** of a component are the bindings declared at the top level of its instance script ([[ref:sec-scoping]]). In this annex, a binding is **updated** if it is the target (or the root object of the target) of an assignment expression, an update expression, or a `bind:` directive anywhere in the component, and **reassigned** if it is the target of an assignment or update expression whose target is the binding itself (not a member of it), or of a `bind:` directive whose expression is the binding itself.

## Mode-dependent early errors {#sec-legacy-mode-errors}

The legacy constructs `$$props`, `$$restProps`, `$:` and `export let` are early errors in runes mode ([[ref:sec-mode-early-errors]], [[ref:sec-script-exports-early-errors]]). Their use is also what makes a legacy component marked ([[ref:sec-unmarked-legacy]]). The tests of this annex exercise these errors together with the legacy semantics ([[ref:legacy.props.runes-invalid]], [[ref:legacy.reactive.runes-invalid]]).

Mixing `on:` directives and event attributes on elements of one component is an error in both modes ([[ref:event.early.mixed]]). Mixing slot elements and render tags is specified by [[ref:legacy.slot.early.snippet-conflict]].
